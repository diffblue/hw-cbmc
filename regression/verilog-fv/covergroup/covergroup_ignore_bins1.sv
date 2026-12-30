module main(input clk, input [2:0] x);

  // 1800-2017 19.5, 19.5.5: ignored values are removed from the bins, and
  // neither ignore_bins nor default bins are cover goals.
  covergroup cg @(posedge clk);
    cp: coverpoint x {
      bins low[] = {[0:3]};
      bins high = {[4:7]};
      ignore_bins reserved = {3, [6:7]};
      bins others = default;
    }
  endgroup

  cg c = new;

  // the only value of 'high' that remains is 5
  assume property (@(posedge clk) x != 4 && x != 1);

endmodule
