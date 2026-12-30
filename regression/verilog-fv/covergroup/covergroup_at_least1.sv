module main(input clk);

  // toggles
  reg x = 0;

  always_ff @(posedge clk)
    x <= !x;

  // 1800-2017 19.7: a bin is covered when it is hit option.at_least times
  covergroup cg @(posedge clk);
    cp1: coverpoint x { bins one = {1}; }
    cp3: coverpoint x { option.at_least = 3; bins one = {1}; }
    cp9: coverpoint x { option.at_least = 9; bins one = {1}; }
  endgroup

  cg c = new;

endmodule
