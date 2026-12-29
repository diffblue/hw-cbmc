// Bind directives with target instances (23.11): only the named
// instances get the bound instance.  Targets by a downward name, in a
// block of a generate loop, by the name of the unit of an enclosing
// instance, by a target scope with a list of instances, and with `$root`;
// a directive in a generate block that only some instances select; an
// interface as the bound instance; a bound module with a directive of its
// own; a defparam of a parameter of a bound instance; references into
// bound instances.
module probe #(parameter int ID = 0) (input logic [7:0] val);
  initial #1 $display("%m: ID=%0d val=%0d", ID, val);
endmodule

interface tap_if (input logic [7:0] val);
  logic [7:0] seen;
  assign seen = val + 8'd100;
  initial #2 $display("%m: seen=%0d", seen);
endinterface

module note #(parameter string S = "note");
  initial #3 $display("%m: %s", S);
endmodule

// a bound module with a directive: its target is not below a bound
// instance
module probe2 (input logic [7:0] val);
  initial #1 $display("%m: val=%0d", val);
  bind top.m1 note n ();
endmodule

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
    leaf #(.K(K * 10)) l ();
    // selected in m2 and m3: an instance of this scope
    bind l probe #(.ID(K)) p_big (val);
  end
endmodule

module top;
  mid #(.K(1)) m1 ();
  mid #(.K(5)) m2 ();
  mid #(.K(9)) m3 ();
  bind m1.l1 probe #(.ID(K)) p (val);
  bind m2.g[1].l probe #(.ID(100 + K)) p (.val(val));
  bind top.m3.l2 probe2 p2 (.*);
  defparam m1.l1.p.ID = 77;
  initial begin
    #4 $display("m2.l1.p_list.ID=%0d m3.big.l.p_big.val=%0d m1.l2.t.seen=%0d",
                m2.l1.p_list.ID, m3.big.l.p_big.val, m1.l2.t.seen);
  end
endmodule

bind leaf : top.m2.l1, top.m3.g[0].l probe #(.ID(200 + K)) p_list (.val(val));
bind $root.top.m1.l2 tap_if t (.val(val));
