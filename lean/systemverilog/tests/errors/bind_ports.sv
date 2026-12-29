// the port connections of a bound instance are checked like those of an
// instantiation in the target scope
module chk(input logic [3:0] v); endmodule
module leaf;
  logic [3:0] y;
endmodule
module top;
  leaf u();
endmodule

bind top.u chk c(y, y);
