module main(input clk);
  logic \sig#1 = 0;
  sequence s(local input logic \v#2 ); !\v#2 ; endsequence
  p1: assert property (@(posedge clk) \sig#1 );
  p2: assert property (@(posedge clk) s(\sig#1 ));
endmodule
