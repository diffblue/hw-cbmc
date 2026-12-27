// an edge of a sequence (9.4.2.4)
module m(input logic clk, a, b);
  sequence s;
    @(posedge clk) a ##1 b;
  endsequence
  initial @(posedge s) $display("s");
endmodule
