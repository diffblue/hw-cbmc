module main(input clk, input valid, input [1:0] cmd);

  // 1800-2017 19.5.2: the transitions are over successive samples of the
  // coverpoint, not over successive clock cycles. There is a sample when
  // 'valid' is set, which is at most every other cycle.
  covergroup cg @(posedge clk iff valid);
    cp: coverpoint cmd {
      bins read_write = (1 => 2);
    }
  endgroup

  cg c = new;

  reg last_valid = 1;

  always_ff @(posedge clk)
    last_valid <= valid;

  assume property (@(posedge clk) !(valid && last_valid));

endmodule
