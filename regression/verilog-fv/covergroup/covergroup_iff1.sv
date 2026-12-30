module main(input clk);

  // reset is active in the first three cycles
  reg [3:0] counter = 0;

  always_ff @(posedge clk)
    if(counter != 15)
      counter <= counter + 1;

  wire rst = counter < 3;

  // 1800-2017 19.5, 19.5.1: guards of coverpoints and of bins
  covergroup cg @(posedge clk);
    cp1: coverpoint counter iff(!rst) {
      bins in_reset = {[0:2]};    // cannot be covered
      bins first = {[0:5]};       // covered, by 3
    }
    cp2: coverpoint counter {
      bins in_reset = {[0:2]};               // covered, by 0
      bins guarded = {[0:2]} iff(!rst);      // cannot be covered
    }
  endgroup

  cg c = new;

endmodule
