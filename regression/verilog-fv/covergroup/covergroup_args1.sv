module main(input clk);

  reg [3:0] x = 0, y = 8;

  always_ff @(posedge clk) begin
    if(x != 7) x <= x + 1;
    if(y != 15) y <= y + 1;
  end

  // 1800-2017 19.3: a generic covergroup. The bins of each instance are
  // separate cover goals.
  covergroup cg(ref logic [3:0] v, input int limit) @(posedge clk);
    cp: coverpoint v {
      bins below = {[0:limit-1]};
      bins above = {[limit:15]};
    }
  endgroup

  cg cx = new(x, 8);
  cg cy = new(y, 10);

endmodule
