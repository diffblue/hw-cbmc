// 23.3.3.2: a variable cannot be connected to an inout port
module child(inout wire [7:0] w);
endmodule
module top;
  logic [7:0] x;
  child c(.w(x));
endmodule
