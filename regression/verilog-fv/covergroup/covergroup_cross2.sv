module main(input clk, input [1:0] op, input [3:0] len);

  // 1800-2017 19.6.1: user-defined cross bins
  covergroup cg @(posedge clk);
    cp_op: coverpoint op { bins rd = {0}; bins wr = {1}; bins idle = {2}; }
    cp_len: coverpoint len { bins short = {[1:3]}; bins long = {[4:15]}; }
    op_x_len: cross cp_op, cp_len {
      bins wr_any = binsof(cp_op.wr);
      bins rd_long = binsof(cp_op) intersect {0} && binsof(cp_len.long);
      ignore_bins no_op = binsof(cp_op.idle);
    }
  endgroup

  cg c = new;

  // no long reads
  assume property (@(posedge clk) !(op == 0 && len >= 4));

endmodule
