module main(input clk);

  reg [2:0] x = 0;

  always_ff @(posedge clk)
    x <= x + 1;

  covergroup cg;
    option.at_least = 2;
    cp: coverpoint x {
      bins zero = {0};              // never sampled
      bins two = {2};               // two samples in one clock cycle
    }
    // 1800-2017 19.5.2: a transition between the samples of one cycle
    tr: coverpoint x { option.at_least = 1; bins same = (4 => 4); }
  endgroup

  // constructed in an initial procedure
  cg c;
  initial c = new;

  always_ff @(posedge clk)
    if(x != 0) begin
      c.sample();
      c.sample();
    end

endmodule
