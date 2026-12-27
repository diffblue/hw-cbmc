// return only in a subroutine (12.8)
module m(input logic clk);
  always @(posedge clk) if (clk) return;
endmodule
