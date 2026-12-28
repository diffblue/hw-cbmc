/*******************************************************************\

Module: Data Structure for the Properties

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ebmc_properties.h"

#include <langapi/language.h>
#include <langapi/language_util.h>
#include <langapi/mode.h>
#include <temporal-logic/normalize_property.h>
#include <verilog/sva_expr.h>

#include "ebmc_error.h"

void ebmc_propertiest::propertyt::copy_results_from(
  const ebmc_propertiest::propertyt &src)
{
  // copy the result fields of the property
  status = src.status;
  bound = src.bound;
  witness_trace = src.witness_trace;
  cti_trace = src.cti_trace;
  failure_reason = src.failure_reason;
  proof_via = src.proof_via;
}

std::string ebmc_propertiest::propertyt::status_as_string() const
{
  auto suffix = failure_reason.has_value() ? ": " + failure_reason.value() : "";

  switch(status)
  {
  case statust::ASSUMED:
    return "ASSUMED";
  case statust::PROVED:
    return "PROVED";
  case statust::PROVED_WITH_BOUND:
    return "PROVED up to bound " + std::to_string(bound);
  case statust::REFUTED:
    return "REFUTED";
  case statust::REFUTED_WITH_BOUND:
    return "REFUTED up to bound " + std::to_string(bound);
  case statust::UNKNOWN:
    return "UNKNOWN" + suffix;
  case statust::UNSUPPORTED:
    return "UNSUPPORTED" + suffix;
  case statust::INCONCLUSIVE:
    return "INCONCLUSIVE" + suffix;
  case statust::FAILURE:
    return "FAILURE" + suffix;
  case statust::DROPPED:
    return "DROPPED" + suffix;
  case statust::DISABLED:
  default:
    UNREACHABLE;
  }
}

ebmc_propertiest ebmc_propertiest::from_transition_system(
  const transition_systemt &transition_system,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  ebmc_propertiest properties;

  for(auto it = transition_system.symbol_table.symbol_module_map.lower_bound(
        transition_system.main_symbol->name);
      it != transition_system.symbol_table.symbol_module_map.upper_bound(
              transition_system.main_symbol->name);
      it++)
  {
    namespacet ns(transition_system.symbol_table);
    const symbolt &symbol = ns.lookup(it->second);

    if(symbol.is_property)
    {
      // The expression is printed as a tree, which may be exponentially
      // larger than the expression. Print it only if it is shown.
      message.conditional_output(
        message.debug(),
        [&ns, &symbol](messaget::mstreamt &mstream)
        {
          mstream << "Property: " << from_expr(ns, symbol.name, symbol.value)
                  << messaget::eom;
        });

      properties.properties.push_back(propertyt());
      properties.properties.back().number = properties.properties.size() - 1;
      properties.properties.back().identifier = symbol.name;
      properties.properties.back().name = symbol.display_name();
      properties.properties.back().original_expr = symbol.value;
      properties.properties.back().location = symbol.location;
      properties.properties.back().mode = symbol.mode;
      properties.properties.back().description =
        id2string(symbol.location.get_comment());
      for(const auto &r : symbol.location.find(ID_requires).get_sub())
        properties.properties.back().required_properties.push_back(r.id());

      // Don't try to prove assumption properties.
      if(properties.properties.back().is_assumption())
      {
        properties.properties.back().assumed();
        properties.properties.back().normalized_expr =
          normalize_property(to_sva_assume_expr(symbol.value).op());
      }
      else
      {
        properties.properties.back().normalized_expr =
          normalize_property(symbol.value);
      }

      message.conditional_output(
        message.debug(),
        [&ns, &symbol, &properties](messaget::mstreamt &mstream)
        {
          mstream << "Normalized property: "
                  << from_expr(
                       ns,
                       symbol.name,
                       properties.properties.back().normalized_expr)
                  << messaget::eom;
        });
    }
  }

  return properties;
}

void ebmc_propertiest::apply_requirements(propertiest &properties)
{
  // use the statuses before any change, so that the order of the
  // properties does not matter
  std::map<irep_idt, const propertyt *> by_identifier;
  for(const auto &p : properties)
    by_identifier[p.identifier] = &p;

  std::map<irep_idt, std::vector<std::string>> missing;
  for(const auto &p : properties)
  {
    if(!p.is_proved())
      continue;
    for(const auto &r : p.required_properties)
    {
      auto it = by_identifier.find(r);
      if(
        it != by_identifier.end() &&
        (it->second->is_proved() || it->second->is_assumed()))
      {
        continue;
      }
      std::string name =
        it == by_identifier.end() ? id2string(r) : id2string(it->second->name);
      if(it != by_identifier.end() && it->second->is_disabled())
        name += " (not checked)";
      missing[p.identifier].push_back(name);
    }
  }

  for(auto &p : properties)
  {
    auto it = missing.find(p.identifier);
    if(it == missing.end())
      continue;
    std::string reason = "proved if ";
    for(std::size_t i = 0; i < it->second.size(); i++)
    {
      if(i != 0)
        reason += i + 1 == it->second.size() ? " and " : ", ";
      reason += it->second[i];
    }
    reason += it->second.size() == 1 ? " holds" : " hold";
    p.inconclusive(reason);
  }
}

void ebmc_propertiest::select_property(
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  if(cmdline.isset("property"))
  {
    // --property may be given more than once; the properties that
    // are given are checked, all others are disabled
    auto property_ids = cmdline.get_values("property");

    // disable all assertions (not: assumptions)
    for(auto &p : properties)
      if(!p.is_assumed())
        p.status = propertyt::statust::DISABLED;

    for(auto &property_id : property_ids)
    {
      bool found = false;

      for(auto &p : properties)
        if(p.name == property_id)
        {
          found = true;
          p.status = propertyt::statust::UNKNOWN;
          break;
        }

      if(!found)
        throw ebmc_errort() << "Property " << property_id << " not found";
    }
  }
}

ebmc_propertiest ebmc_propertiest::from_command_line(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  message_handlert &message_handler)
{
  // Property given as expression on command line?
  if(cmdline.isset('p'))
  {
    // NuSMV also uses -p
    namespacet ns(transition_system.symbol_table);

    auto language = get_language_from_mode(transition_system.main_symbol->mode);

    auto property_string = cmdline.get_value('p');

    exprt expr;
    if(language->to_expr(
         property_string,
         id2string(transition_system.main_symbol->module),
         expr,
         ns,
         message_handler))
    {
      throw ebmc_errort() << "failed to parse the given property expression";
    }

    // We want the property to be boolean.
    expr = typecast_exprt::conditional_cast(expr, bool_typet{});

    // We give it an implict always, as in SVA

    if(expr.id() != ID_sva_always)
      expr = sva_always_exprt(expr);

    std::string expr_as_string;
    language->from_expr(expr, expr_as_string, ns);
    messaget message(message_handler);
    message.debug() << "Property: " << expr_as_string << messaget::eom;
    message.debug() << "Mode: " << transition_system.main_symbol->mode
                    << messaget::eom;

    ebmc_propertiest properties;
    properties.properties.push_back(propertyt());
    auto &p = properties.properties.back();
    p.original_expr = expr;
    p.normalized_expr = normalize_property(expr);
    p.mode = transition_system.main_symbol->mode;
    p.location.make_nil();
    p.description = expr_as_string;
    p.name = "command-line assertion";

    return properties;
  }
  else
  {
    // Pull properties from the transition system.
    auto properties =
      from_transition_system(transition_system, message_handler);

    // We optionally may select a subset.
    properties.select_property(cmdline, message_handler);

    return properties;
  }
}
