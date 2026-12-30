module main(input clk, input [1:0] op, input [7:0] data);

  // 1800-2017 19.5.3: automatic bins for integral coverpoints
  covergroup cg @(posedge clk);
    cp_op: coverpoint op;        // 4 bins
    cp_data: coverpoint data {
      option.auto_bin_max = 4;   // 4 bins with 64 values each
    }
  endgroup

  cg c = new;

  // the inputs are constrained by assumptions
  assume property (@(posedge clk) op != 3);
  assume property (@(posedge clk) data < 128);

endmodule
