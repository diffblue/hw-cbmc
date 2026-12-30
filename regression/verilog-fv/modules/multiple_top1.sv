// several top-level modules given with --top; C is not part of the design
module A(input clk, input [3:0] x);
  reg [3:0] r = 0;
  always @(posedge clk) r <= x;
  pa: assert property (@(posedge clk) r != 5);
endmodule

module B(input clk);
  reg [1:0] c = 0;
  always @(posedge clk) c <= c + 1;
  pb: assert property (@(posedge clk) c != 3);
endmodule

module C(input clk);
  pc: assert property (@(posedge clk) 0);
endmodule
