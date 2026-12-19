// 23.3.2.3: an implicit named port connection needs equivalent types
module child(input logic [7:0] d);
endmodule
module top;
  logic [3:0] d;
  child c(.d);
endmodule
