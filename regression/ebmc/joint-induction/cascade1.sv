module main(input clk);
  reg [2:0] c = 0;
  reg a = 0;

  always @(posedge clk) begin
    c <= (c == 3) ? 0 : c + 1;
    a <= (c == 7);
  end

  // p_c is true, but not 1-inductive.
  p_c: assert property (@(posedge clk) c != 7);

  // p_a is true, and 1-inductive relative to p_c.
  // When p_c is dropped, p_a has to be dropped, too.
  p_a: assert property (@(posedge clk) a == 0);
endmodule
