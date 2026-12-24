// always_latch, with both front ends
module main(input clk, input en, input [3:0] d);
  logic [3:0] q;
  always_latch
    if(en)
      q <= d;
endmodule
