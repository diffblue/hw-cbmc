# OpenSTA power of a design whose registers all hold the value s, so that
# only the clocks switch. Sourced by the STA script of gt_flow.sh, which
# takes the mean over s = 0 and s = 1 as the clock energy; see
# power/CLOCK_ENERGY.md.
#
# OpenSTA weighs every state-dependent internal_power group (one with a
# 'when' condition) by the probability of its condition, which it computes
# from the duties of the pins named in the condition as if they were
# independent. The clock-pin conditions of NanGate45's flip-flops name
# both Q and QN, which are complementary: at duty 0.5 their weights add
# up to 0.5 instead of 1. The product is exact when every pin in the
# condition is constant. Here every register holds s: its data pins have
# duty s, so that OpenSTA propagates the state s to Q (and !s to QN), and
# its asynchronous set and clear pins are inactive. Every input is
# constant at s, and only the clocks switch.

# The inactive value of an asynchronous set or clear pin: the opposite of
# the value whose edge sets or clears the register.
proc hold_inactive_value {pin} {
  global hold_inactive_cache
  set cell [get_lib_cells -of_objects [get_cells -of_objects $pin]]
  set name [get_property $pin lib_pin_name]
  set key "[get_full_name $cell]/$name"
  if {![info exists hold_inactive_cache($key)]} {
    set value 1
    foreach arc_set [$cell timing_arc_sets] {
      if {[$arc_set role] == "Reg Set/Clr" && [[$arc_set from] name] == $name} {
        set arc [lindex [$arc_set timing_arcs] 0]
        set value [expr {[$arc from_edge_name] == "fall" ? 1 : 0}]
        break
      }
    }
    set hold_inactive_cache($key) $value
  }
  return $hold_inactive_cache($key)
}

# Writes report_power with every register holding s to the file rpt, and
# returns the number of register outputs whose duty is not 0 or 1, whose
# state is therefore not determined (e.g. a register with an enable: with
# the enable at 0, OpenSTA takes the state's duty to be 0.5).
proc hold_power {s rpt} {
  set async [all_registers -async_pins]
  foreach p $async { set is_async($p) 1 }
  set data {}
  foreach p [all_registers -data_pins] {
    if {![info exists is_async($p)]} { lappend data $p }
  }
  set_power_activity -input -activity 0 -duty $s
  if {[llength $data]} {
    set_power_activity -pins $data -activity 0 -duty $s
  }
  set inactive(0) {}
  set inactive(1) {}
  foreach p $async { lappend inactive([hold_inactive_value $p]) $p }
  foreach v {0 1} {
    if {[llength $inactive($v)]} {
      set_power_activity -pins $inactive($v) -activity 0 -duty $v
    }
  }
  report_power -digits 8 > $rpt
  set open 0
  foreach p [all_registers -output_pins] {
    set duty [lindex [get_property $p activity] 1]
    if {$duty > 1e-6 && $duty < 1 - 1e-6} { incr open }
  }
  return $open
}
