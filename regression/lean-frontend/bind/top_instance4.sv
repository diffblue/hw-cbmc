// tb is not part of the design with --top main
module chk(input logic clk, input logic v);
  p_bad: assert property (@(posedge clk) v != 0);
endmodule

module sub(input logic clk, input logic v);
endmodule

module main(input clk);
  sub b(clk, 1'b0);
  p0: assert property (@(posedge clk) 1);
endmodule

module tb;
  logic clk = 0;
  main m(clk);
endmodule

bind tb.m.b chk i_c(.*);
