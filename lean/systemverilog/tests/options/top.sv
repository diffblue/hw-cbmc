`include "w.svh"
module top #(parameter N = 4, parameter type T = logic) ();
  logic [N-1:0] v;
  T t;
  logic [`W-1:0] w;
endmodule
