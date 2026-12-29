// Bind directives (23.11, A.1.4) with target instances: a hierarchical
// name, a target scope with a list of target instances, targets in
// generate blocks and in an array of instances, `$root`, upward names,
// and directives in generate blocks.  Only the named instances get the
// bound instance: the references `m1.l1.p.ID` etc. are checked, and a
// reference to a bound instance of another instance would be an error
// (tests/errors/bind_other_instance.sv).  The references to the
// parameters of the bound instances are not in constant expressions
// (23.11, tests/errors/bind_param_ref_*.sv).

module probe #(parameter int ID = 0) (input logic [7:0] val);
endmodule

interface tap_if (input logic [7:0] val);
  logic [7:0] seen;
  assign seen = val;
endinterface

module leaf #(parameter int K = 1);
  logic [7:0] val = K;
endmodule

module mid #(parameter int K = 1);
  leaf #(.K(K)) l1 ();
  leaf #(.K(K + 1)) l2 ();
  for (genvar i = 0; i < 2; i++) begin : g
    leaf #(.K(K + 10 + i)) l ();
  end
  if (K > 4) begin : big
    leaf l ();
    // a directive in a generate block that is selected in `m2` and `m3`
    // only: an instance of this scope, and one by an upward name
    bind l probe #(.ID(K)) p_big (val);
    bind l1 tap_if t_big (.*);
  end
endmodule

module top;
  mid #(.K(1)) m1 ();
  mid #(.K(5)) m2 ();
  mid #(.K(9)) m3 ();
  leaf arr [1:0] ();
  // a downward name; the parameter value is resolved in the target
  bind m1.l1 probe #(.ID(K)) p (val);
  // a block of a generate loop
  bind m2.g[1].l probe #(.ID(100 + K)) p (.val(val));
  // the name of the unit of an enclosing instance
  bind top.m3.l2 probe p (.*);
  // an element of an array of instances
  bind arr[1] probe p (.val);
  wire [31:0] id1 = m1.l1.p.ID, id2 = m2.l1.p_list.ID, id3 = m2.big.l.p_big.ID;
  wire [7:0] s1 = m2.l1.t_big.seen, s2 = m3.l1.t_big.seen;
endmodule

// a target scope with a list of target instances
bind leaf : top.m2.l1, top.m3.g[0].l probe #(.ID(200 + K)) p_list (.val(val));
// `$root`, and an interface as the bound instance
bind $root.top.m1.l2 tap_if t (.val(val));

// a second top-level module with a directive for an instance of the first
module other;
  bind top.m1 probe p_other (.val(8'd0));
  wire [7:0] seen = top.m1.l2.t.seen;
endmodule
