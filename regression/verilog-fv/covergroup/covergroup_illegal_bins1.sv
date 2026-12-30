module main(input clk);

  // count up from 0 to 5
  reg [3:0] x = 0;

  always_ff @(posedge clk)
    if(x != 5)
      x <= x + 1;

  // 1800-2017 19.5.6: a sample that hits an illegal bin is an error
  covergroup cg @(posedge clk);
    cp: coverpoint x {
      bins low = {[0:4]};
      illegal_bins bad = {5};           // hit in state 5
      illegal_bins overflow = {[6:15]}; // never hit
      illegal_bins down = (3 => 2);     // never hit
    }
  endgroup

  cg c = new;

endmodule
