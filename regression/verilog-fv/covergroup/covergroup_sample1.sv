module main(input clk);

  reg [3:0] counter = 0;

  always_ff @(posedge clk)
    counter <= counter + 1;

  // 1800-2017 19.8: a covergroup without event is sampled with sample()
  covergroup cg;
    cp: coverpoint counter {
      bins four = {4};      // covered
      bins five = {5};      // cannot be covered
    }
  endgroup

  cg c = new;

  always_ff @(posedge clk)
    if(!counter[0])
      c.sample();

endmodule
