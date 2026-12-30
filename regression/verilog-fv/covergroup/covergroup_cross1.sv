module main(input clk, input we);

  // the bank is the low bit of a counter, and only bank 0 is written
  reg [1:0] addr = 0;

  always_ff @(posedge clk)
    addr <= addr + 1;

  wire bank = addr[0];
  wire write = we && !bank;

  // 1800-2017 19.6: a cover goal for each cross product
  covergroup cg @(posedge clk);
    cp_op: coverpoint write { bins rd = {0}; bins wr = {1}; }
    cp_bank: coverpoint bank { bins b0 = {0}; bins b1 = {1}; }
    op_x_bank: cross cp_op, cp_bank;
  endgroup

  cg c = new;

endmodule
