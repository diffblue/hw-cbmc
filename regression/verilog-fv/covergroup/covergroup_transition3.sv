module main(input clk);

  // 0, 1, ..., 7, 0, ...
  reg [2:0] x = 0;

  always_ff @(posedge clk)
    x <= x + 1;

  covergroup cg @(posedge clk);
    cp: coverpoint x {
      bins goto_next = (1 [->1] => 3);         // cannot be covered
      bins goto_two = ([0:1] [->2] => 2);      // covered
      bins nonconsecutive = (3 [=1] => 5);     // covered
      // these have the ignored transition (1800-2017 19.5.5)
      bins ignored = (1 => 2 => 3 => 4);       // not a bin
      bins across = (1 [=1] => 4);             // cannot be covered
      bins around = ([1:3] => [2:4] => [3:5]); // covered, by 3, 4, 5
      ignore_bins ig = (2 => 3);
      illegal_bins hit = (5 => 6);
      illegal_bins never_hit = (5 => 7), (6 => 5);
    }
    other: coverpoint x {
      bins low = {[0:3]};
      illegal_bins rest = default;
    }
  endgroup

  cg c = new;

endmodule
