// 23.3.3.2, 6.22.2: a ref port and its connection have equivalent types
module child(ref logic [31:0] r);
endmodule
module top;
  bit [31:0] x;
  child c(.r(x));
endmodule
