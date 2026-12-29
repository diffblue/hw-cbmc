// bind to an instance by its path: the module given with --top is also instantiated by tb
module chk(input logic clk, input logic v);
  p_bad: assert property (@(posedge clk) v != 0);
endmodule

module sub(input logic clk, input logic v);
endmodule

module main(input clk);
  sub b(clk, 1'b0);
  bind main.b chk i_c(.*);
  p0: assert property (@(posedge clk) 1);
endmodule

module tb;
  logic clk = 0;
  main m(clk);
endmodule
