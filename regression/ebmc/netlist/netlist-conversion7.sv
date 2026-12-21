module main(input clk, input rst, input [3:0] req);

  // A 4 x 4 matrix in a two-dimensional packed array that is reset
  // element by element in nested loops, and otherwise loaded from n,
  // which an always_comb block builds by element writes.
  logic [3:0][3:0] m, n;

  initial m = 0;

  always_comb begin
    n = m;
    for(int r = 0; r < 4; r++)
      for(int c = 0; c < 4; c++)
        if(req[r] && r != c) n[r][c] = 1'b1;
  end

  always_ff @(posedge clk)
    if(rst) begin
      for(int r = 0; r < 4; r++)
        for(int c = 0; c < 4; c++)
          m[r][c] <= 1'b0;
    end
    else
      m <= n;

  // fails when req[3] is high and rst is low in the first cycle
  p0: assert property (@(posedge clk) m[3][2] == 1'b0);

  // holds
  p1: assert property (@(posedge clk) m[2][2] == 1'b0);

endmodule
