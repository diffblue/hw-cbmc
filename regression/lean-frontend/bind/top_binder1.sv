// bind to all instances of a module, in a module that is not instantiated
module chk(input logic clk, input logic v);
  p_bad: assert property (@(posedge clk) v != 0);
endmodule

module sub(input logic clk, input logic v);
endmodule

module main(input clk);
  sub b(clk, 1'b0);
  p0: assert property (@(posedge clk) 1);
endmodule

module binder;
  bind sub chk i_c(.*);
endmodule
