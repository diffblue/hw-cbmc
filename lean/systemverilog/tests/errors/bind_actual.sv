// the actuals of a bound instance are resolved in the target scope
// (23.11): `x` is declared where the directive is written, not in `leaf`
module chk(input logic [3:0] v); endmodule
module leaf;
  logic [3:0] y;
endmodule
module top;
  logic [3:0] x;
  leaf u();
  bind leaf chk c(.v(x + 4'd1));
endmodule
