module main(input clk, input a);
  // nuXmv rejects identifier components that do not start with a
  // letter or '_', such as '$36$past1' or '1x', and keywords
  reg \1x , \word1 , \READ ;
  always @(posedge clk) begin
    \1x <= a;
    \word1 <= \1x ;
    \READ <= \word1 ;
  end
  p0: assert property (@(posedge clk) \1x == $past(a));
endmodule
