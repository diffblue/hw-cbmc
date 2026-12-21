module main(input clk, input rst, input set);

  // A two-dimensional packed array that is reset element by element, and
  // otherwise loaded from n, which an always_comb block builds by element
  // writes.
  logic [1:0][1:0] m, n;

  initial m = 0;

  always_comb begin
    n = m;
    if(set) n[1][0] = 1'b1;
  end

  always_ff @(posedge clk)
    if(rst) begin
      m[0][0] <= 1'b0;
      m[0][1] <= 1'b0;
    end
    else
      m <= n;

  // fails when set is high and rst is low in the first cycle
  p0: assert property (@(posedge clk) m[1][0] == 1'b0);

endmodule
