/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_TYPECHECK_H
#define CPROVER_VERILOG_TYPECHECK_H

#include <util/mp_arith.h>
#include <util/replace_expr.h>
#include <util/symbol_table_base.h>
#include <util/typecheck.h>

#include "verilog_expr.h"
#include "verilog_parse_tree.h"
#include "verilog_symbol_table.h"
#include "verilog_typecheck_expr.h"

#include <functional>
#include <optional>
#include <set>

bool verilog_typecheck(
  symbol_table_baset &,
  const irep_idt &module_identifier,
  verilog_standardt,
  bool warn_implicit_nets,
  message_handlert &message_handler);

/// copies the source of the given Verilog module or package
/// into the symbol table
symbolt &copy_module_source(
  const verilog_parse_treet::itemt module_item,
  const irep_idt &module_identifier,
  symbol_table_baset &);

/*******************************************************************\

   Class: verilog_typecheckt

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

class verilog_typecheckt:
  public verilog_typecheck_exprt,
  public verilog_symbol_tablet
{
public:
  verilog_typecheckt(
    verilog_standardt _standard,
    bool warn_implicit_nets,
    symbol_table_baset &_symbol_table,
    message_handlert &_message_handler)
    : verilog_typecheck_exprt(
        _standard,
        warn_implicit_nets,
        ns,
        _message_handler),
      verilog_symbol_tablet(_symbol_table),
      ns(_symbol_table),
      assertion_counter(0)
  {}

  // type checking for all "item containers", which includes
  // all "design elements" (modules, programs, interfaces,
  // checkers, packages, primitives, and configurations)
  void typecheck_design_element(
    const verilog_module_sourcet &,
    symbolt &,
    irep_idt module_instance);

  // type checking for compilation-unit scoped nets, variables,
  // typedefs, functions, tasks, parameters
  void typecheck_decl(const verilog_declt &);
  void typecheck_parameter_decl(const verilog_module_itemt &);
  void
  typecheck_property_declaration(const class verilog_property_declarationt &);
  void typecheck_class(const verilog_classt &);

protected:
  const namespacet ns;

  // look up the module symbol
  symbolt &module_symbol()
  {
    PRECONDITION(!module_identifier.empty());
    return symbol_table_lookup(module_identifier);
  }

  // Parameters.
  // defparam assignments. Map from module instance names
  // to a map from parameter names to values. The source location of
  // a value is that of its defparam. The instance may be below an
  // instance of the module, and is then passed on when that instance
  // is elaborated.
  using defparamst = std::map<irep_idt, std::map<irep_idt, exprt>>;
  defparamst defparams;

  // Elaboration
  using module_itemst = verilog_module_sourcet::module_itemst;

  // Bind directives, IEEE 1800-2017 23.11. Directives that target the
  // design element that is currently being elaborated are applied in
  // place; all others are registered for later application.
  void elaborate_bind_directive(
    const class verilog_bind_directivet &,
    module_itemst &dest);

  verilog_module_exprt elaborate(const verilog_module_sourcet &);
  module_itemst elaborate_level(const module_itemst &);
  void elaborate_symbol_rec(irep_idt) override;
  static std::pair<typet, exprt>
  parameter_type_and_value(const typet &, exprt folded);
  void check_enum_name_value(
    const exprt &unconverted,
    const exprt &converted,
    const verilog_enum_typet &);
  void add_symbol(symbolt);
  void collect_symbols(const typet &);
  void collect_symbols(const verilog_module_sourcet &);
  void collect_symbols(const verilog_module_itemt &);
  void collect_implicit_nets(const module_itemst &);
  void collect_symbols(const verilog_declt &);
  void collect_symbols(const verilog_function_or_task_declt &);
  void collect_symbols(const verilog_classt &);
  void collect_symbols(const verilog_lett &);
  void collect_symbols(const verilog_statementt &);
  void collect_symbols(const verilog_property_declarationt &);
  void collect_symbols(const verilog_sequence_declarationt &);
  void
  collect_symbols(const typet &, const verilog_parameter_declt::declaratort &);
  void collect_port_symbols(const verilog_declt &);
  std::vector<irep_idt> symbols_added;
  std::set<irep_idt> let_symbols;

  // The scope of the declaration of symbols that are elaborated on
  // demand, e.g., typedefs and enum names. Their first use may be in
  // a nested scope, e.g., a procedural block.
  struct declaration_scopet
  {
    named_blockst named_blocks;
    irep_idt function_or_task_name;
  };
  std::map<irep_idt, declaration_scopet> declaration_scopes;
  void record_declaration_scope(irep_idt identifier);

  // instances
  void process_design_element_instantiations(verilog_module_exprt &);
  void add_generate_block_symbols(
    const verilog_module_itemt &,
    std::vector<irep_idt> &dest);
  // The scope that a prefix of the hierarchical name of a defparam refers
  // to: a symbol, or an instance in a design element that is not
  // instantiated yet.
  struct defparam_scopet
  {
    irep_idt identifier;
    // the design element of an instance that is not instantiated yet
    irep_idt design_element;
    bool has_symbol;
    bool is_instance_array;
  };
  defparam_scopet defparam_scope(const exprt &);
  irep_idt defparam_target(const exprt &lhs);
  void process_parameter_override(const class verilog_parameter_overridet &);
  void process_parameter_override(const verilog_module_itemt &);
  void for_each_instantiation(
    verilog_module_itemt &,
    const std::function<void(verilog_module_itemt &)> &);

  // The instances of a design element are parameterized on demand: an
  // instance after the interface instances that are bound to its
  // interface ports, since the interface type of a port is that of the
  // bound instance, and when one of its members is referred to before,
  // e.g., by $bits(f.q) in a parameter value of another instance.
  // Otherwise, the order is that of the instantiations. The port
  // connections are type checked afterwards, in the order of the
  // instantiations.
  struct instance_sitet
  {
    verilog_instt *inst;
    verilog_instt::instancet *instance;

    // the scope of the instantiation
    named_blockst named_blocks;
    std::map<irep_idt, mp_integer> genvars;

    enum class statet
    {
      TO_DO,
      // The parameter values or the connections of the interface ports
      // are evaluated, or the instance is completed, see
      // complete_instance; a reference to a member of the instance is
      // a cycle.
      IN_PROGRESS,
      // The instance waits for the interface instances bound to its
      // interface ports. A reference to one of its members completes
      // it right away.
      WAITING,
      DONE
    } state = statet::TO_DO;

    // the parameter values, constant-folded
    exprt::operandst parameter_assignments;

    // the interface instances bound to the interface ports
    std::map<irep_idt, exprt> interface_port_actuals;
  };

  struct instance_sitest
  {
    std::vector<instance_sitet> sites;
    std::map<irep_idt, std::size_t> site_of_instance;

    // the sites being parameterized, innermost last
    std::vector<std::size_t> stack;

    // The interface ports that were given the default interface type
    // since the bound instance was not parameterized yet, by site.
    std::vector<std::pair<std::size_t, irep_idt>> default_ports;
  };

  // while the instances of the design element are parameterized
  std::optional<instance_sitest> instance_sites;

  std::optional<std::size_t> instance_site(const irep_idt &) const;
  std::set<std::size_t> instance_site_dependencies(std::size_t) const;
  void in_instance_scope(std::size_t site, const std::function<void()> &);
  void parameterize_instance(std::size_t site);
  void wait_for_instance(std::size_t dependency);
  void complete_instance(std::size_t site);
  void instantiate_instance(std::size_t site);
  bool parameterize_instance_on_demand(
    const irep_idt &instance_identifier,
    const source_locationt &) override;
  void check_default_interface_types();
  bool same_interface_type(
    const irep_idt &port_identifier,
    const typet &port_type,
    const exprt &actual);
  bool same_interface_parameters(const irep_idt &, const irep_idt &);
  exprt::operandst
  folded_parameter_assignments(exprt::operandst parameter_assignments);
  void typecheck_instance_connections(class verilog_instt &);
  void parameterize_instantiated_design_elements(class verilog_inst_builtint &);

  void elaborate_inst(const verilog_inst_baset &);

  void
  elaborate_inst(const verilog_inst_baset &, const verilog_instt::instancet &);

  void elaborate_module_instances(const verilog_module_itemt &);

  // instance arrays, 1800-2017 23.3.2
public:
  // One dimension of an instance array, [left:right],
  // with the indices as written.
  struct instance_array_dimt
  {
    mp_integer left, right;

    mp_integer size() const
    {
      return (left <= right ? right - left : left - right) + 1;
    }
  };

  using instance_array_dimst = std::vector<instance_array_dimt>;

protected:
  instance_array_dimst
  instance_array_dimensions(const typet &, const source_locationt &);

  void elaborate_instance_array(
    const verilog_inst_baset &,
    const verilog_instt::instancet &);

  void parameterize_instance_array(
    const verilog_instt &,
    const verilog_instt::instancet &,
    const irep_idt &design_element_identifier,
    const exprt::operandst &parameter_assignments);

  void expand_instance_array(
    const verilog_instt::instancet &,
    verilog_instt::instancest &dest);

  exprt instance_array_element_connection(
    const exprt &connection,
    const typet &port_type,
    const instance_array_dimst &,
    const mp_integer &number_of_elements,
    const mp_integer &element_index,
    const source_locationt &);

  // How an instance is instantiated: the parameter assignments and the
  // defparams. The parameter assignments include those of the interface
  // ports, see interface_port_assignments. This is recorded on the
  // symbol of an interface instance, and on the symbol of an interface
  // port, and is the interface type of an interface port bound to it.
  struct verilog_instantiationt
  {
    exprt::operandst parameter_assignments;
    std::map<irep_idt, exprt> defparams;
  };

  static irept instantiation_record(const verilog_instantiationt &);
  static verilog_instantiationt instantiation_of_record(const irept &);
  static void set_instantiation(symbolt &, const verilog_instantiationt &);
  std::optional<irept>
  get_instantiation_record(const irep_idt &instance_identifier) const;

  // Specialize a design element (module, interface, program, ...)
  // to a given instance identifier and parameter assignment
  irep_idt instantiate_design_element(
    const source_locationt &location,
    const irep_idt &design_element_identifier,
    const irep_idt &design_element_base_name,
    const irep_idt &instance_identifier,
    const exprt::operandst &parameter_assignment,
    const std::map<irep_idt, exprt> &defparams);

  // The parameter assignments of the interface ports of a design element
  // set the interface types of the ports in the source of the design
  // element.
  static void set_interface_port_types(
    verilog_module_sourcet &,
    const exprt::operandst &interface_port_assignments);

  std::vector<verilog_parameter_declt::declaratort>
  get_parameter_declarators(const verilog_module_sourcet &);

  std::list<exprt> get_parameter_values(
    const verilog_module_sourcet &,
    const exprt::operandst &parameter_assignment,
    const std::map<irep_idt, exprt> &defparams);

  void set_parameter_values(
    verilog_module_sourcet &,
    const source_locationt &instance_location,
    const std::list<exprt> &parameter_values);

  // interfaces
  void check_module_ports(const verilog_module_sourcet &);
  std::map<irep_idt, exprt> interface_port_actuals(
    const irep_idt &module_identifier,
    const verilog_instt::instancet &);
  exprt interface_port_actual(const exprt &);
  exprt::operandst
  interface_port_assignments(const std::map<irep_idt, exprt> &actuals) const;
  irept interface_type_of_actual(const exprt &actual) const;
  void instantiate_interface_ports(const verilog_declt &port_decl);
  void interface_members(
    const irep_idt &identifier,
    const typet &,
    std::vector<const symbolt *> &dest) const;
  void connect_interface_members(exprt::operandst &, const module_typet &);
  void connect_interface_members(
    const symbol_exprt &port,
    const exprt &actual,
    const std::vector<const module_typet::portt *> &members,
    exprt::operandst &dest) const;
  void instantiate_interface_port(
    const typet &,
    const source_locationt &,
    const irep_idt &interface_module_id,
    const irep_idt &interface_base_name,
    const irep_idt &base_name,
    const irep_idt &identifier,
    const irept &interface_type);
  void interface_module_item(const class verilog_module_itemt &);
  void interface_block(const class verilog_blockt &);
  void interface_generate_block(const class verilog_generate_blockt &);
  void interface_statement(const class verilog_statementt &);
  // Add the symbol for the scope introduced by a named block, which may be
  // a block statement or a generate block.
  void
  add_named_block_symbol(const irep_idt &base_name, const source_locationt &);

  // type checking

  typedef enum
  {
    A_CONTINUOUS,
    A_BLOCKING,
    A_NON_BLOCKING,
    A_PROCEDURAL_CONTINUOUS
  } vassignt;

  // statements
  void convert_statement(class verilog_statementt &);
  void convert_function_call_or_task_enable(class verilog_function_callt &);
  void convert_block(class verilog_blockt &);
  void convert_case(class verilog_case_statement_baset &);
  void convert_if(class verilog_ift &);
  void convert_event_guard(class verilog_event_guardt &);
  void convert_delay(class verilog_delayt &);
  void convert_for(class verilog_fort &);
  void convert_force(class verilog_forcet &);
  void convert_forever(class verilog_forevert &);
  void convert_while(class verilog_whilet &);
  void convert_do_while(class verilog_do_whilet &);
  void convert_repeat(class verilog_repeatt &);
  void convert_return(class verilog_returnt &);
  void convert_assign(class verilog_assignt &, bool blocking);
  static std::optional<irep_idt>
  compound_operator_id(const irep_idt &statement_id);
  void convert_procedural_continuous_assign(
    class verilog_procedural_continuous_assignt &);
  void convert_prepostincdec(class verilog_statementt &);
  void convert_assert_assume_cover(verilog_assert_assume_cover_statementt &);
  void convert_assume(verilog_assume_statementt &);

  // module items
  void convert_decl(class verilog_declt &);
  void convert_function_or_task(class verilog_function_or_task_declt &);
  void convert_class(class verilog_classt &);
  void convert_always_base(class verilog_always_baset &);
  void convert_initial(class verilog_initialt &);
  void convert_continuous_assign(class verilog_continuous_assignt &);
  void convert_assert_assume_cover(verilog_assert_assume_cover_module_itemt &);
  // 'whole' is false when the symbol is only partially assigned
  // (bit-select, part-select, member).
  void check_lhs(const exprt &lhs, vassignt vassign, bool whole = true);

  // Variables written by a continuous assignment to the whole variable, and
  // variables written procedurally. 1800-2017 6.5 permits at most one
  // continuous assignment to a variable, and does not permit mixing it with
  // procedural assignments.
  std::set<irep_idt> variable_continuous_drivers;
  std::set<irep_idt> variable_procedural_drivers;
  void convert_assignments(exprt &trans);
  void convert_module_item(class verilog_module_itemt &);
  void convert_property_declaration(class verilog_property_declarationt &);
  void convert_sequence_declaration(class verilog_sequence_declarationt &);

  // identifiers
  void preresolve_identifiers(exprt &);

  void integer_expr(exprt &expr);

  void instantiate_port_connections(
    const std::string &instance,
    const verilog_inst_baset::instancet &,
    const symbolt &symbol,
    exprt &trans);

  void typecheck_port_connections(
    verilog_inst_baset::instancet &,
    const symbolt &symbol);

  void typecheck_builtin_port_connections(verilog_inst_baset::instancet &);

  void typecheck_port_connection(exprt &op, const module_typet::portt &);
  void
  typecheck_interface_array_port_connection(exprt &op, const typet &port_type);

  // 1800-2017 6.5: variables cannot be connected to an inout port.
  void check_inout_connection(const exprt &op, const module_typet::portt &port);

  bool replace_symbols(const replace_mapt &what, exprt &dest);
  void replace_symbols(const std::string &target, exprt &dest);

  irep_idt class_identifier(const irep_idt &base_name) const;
  bool is_class_constructor(const verilog_function_or_task_declt &) const;

  // to be overridden
  virtual void convert_statements(verilog_module_exprt &);

  // to be overridden
  bool implicit_wire(
    const irep_idt &identifier,
    const symbolt *&,
    const typet &) override;

  // generate constructs
  void elaborate_generate_assign(
    const verilog_generate_assignt &,
    module_itemst &dest);
  void elaborate_generate_block(
    const verilog_generate_blockt &,
    module_itemst &dest);
  [[nodiscard]] module_itemst
  elaborate_generate_item(const verilog_module_itemt &);
  void
  elaborate_generate_item(const verilog_module_itemt &src, module_itemst &dest);
  void elaborate_generate_if(const verilog_generate_ift &, module_itemst &dest);
  void
  elaborate_case_generate(const verilog_case_generatet &, module_itemst &dest);
  void elaborate_genvar_decl(const verilog_genvar_declt &, module_itemst &);
  void
  elaborate_generate_for(const verilog_generate_fort &, module_itemst &dest);
  exprt
  generate_for_loop_index(const verilog_module_itemt &initialization) const;
  void add_loop_index_symbol(
    const irep_idt &block_base_name,
    const exprt &loop_index);

  // 1800-2017 27.6: the generate constructs of a scope are numbered in
  // the order in which they appear, starting with 1. The numbers are
  // recorded on the constructs before the elaboration.
  static void number_generate_constructs(module_itemst &);
  irep_idt unnamed_generate_block_name(std::size_t construct_number);
  void elaborate_conditional_generate_branch(
    const verilog_module_itemt &,
    std::size_t construct_number,
    module_itemst &dest);

  // generate state
  typedef std::map<irep_idt, mp_integer> genvarst;
  genvarst genvars;

  mp_integer genvar_value(const irep_idt &identifier) override
  {
    genvarst::const_iterator it=genvars.find(identifier);
    if(it==genvars.end())
      return -1;
    else
      return it->second;
  }

  // interpreter state
  typedef std::map<irep_idt, exprt> varst;
  varst vars;

  exprt var_value(const irep_idt &identifier) override {
    varst::const_iterator it=vars.find(identifier);
    if(it==vars.end())
      return nil_exprt();
    else
      return it->second;
  }

  // constant function calls, 13.4.3 IEEE 1800-2017
  exprt
  elaborate_constant_function_call(const class function_call_exprt &) override;

  void verilog_interpreter(const class verilog_statementt &);
  
  // counter for assertions
  unsigned assertion_counter;
};

#endif
