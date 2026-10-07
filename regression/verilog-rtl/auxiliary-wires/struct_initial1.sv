module main(input clk);

  struct {
    logic [7:0] f;
    logic [5:0] h [0:1];
  } s;

  initial begin
    s.f = 0;
    s.h[0] = 0;
    s.h[1] = 0;
  end

  always @(posedge clk)
    s <= s;

  p0: assert property (@(posedge clk) s.f == 0);

endmodule
