// defparam in a module that is not instantiated, with --top
module sub #(parameter P = 1) (input logic clk);
  p0: assert property (@(posedge clk) P == 2);
endmodule

module main(input clk);
  sub b(clk);
endmodule

module annotate;
  defparam main.b.P = 2;
endmodule
