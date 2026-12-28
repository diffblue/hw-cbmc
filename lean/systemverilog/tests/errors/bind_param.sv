// the parameter values of a bound instance are resolved in the target
// scope (23.11): `N` is a parameter of `top`, not of `leaf`
module chk #(parameter int W = 1) (input logic [W-1:0] v); endmodule
module leaf;
  logic [3:0] y;
endmodule
module top;
  localparam int N = 4;
  leaf u();
  bind u chk #(.W(N)) c(.v(y));
endmodule
