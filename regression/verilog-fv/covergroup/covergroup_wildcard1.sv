module main(input clk);

  reg [3:0] x = 0;

  // even numbers only
  always_ff @(posedge clk)
    x <= x + 2;

  // 1800-2017 19.5.4: wildcard bins
  covergroup cg @(posedge clk);
    cp: coverpoint x {
      wildcard bins high = {4'b1??0};   // covered, by 8
      wildcard bins odd = {4'b???1};    // cannot be covered
    }
  endgroup

  cg c = new;

endmodule
