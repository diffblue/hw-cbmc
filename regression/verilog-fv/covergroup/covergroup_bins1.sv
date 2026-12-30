module main(input clk);

  // count up from 0 to 10, and wrap around
  reg [7:0] counter = 0;

  always_ff @(posedge clk)
    counter <= counter == 10 ? 0 : counter + 1;

  // 1800-2017 19.5.1: each bin is a cover goal
  covergroup cg @(posedge clk);
    cp: coverpoint counter {
      bins one = {1};            // covered
      bins set = {3, 200};       // covered, by 3
      bins range = {[5:20]};     // covered, by 5
      bins never = {[11:$]};     // cannot be covered
      bins each[] = {[9:11]};    // each[9], each[10] covered, each[11] not
    }
  endgroup

  cg c = new;

endmodule
