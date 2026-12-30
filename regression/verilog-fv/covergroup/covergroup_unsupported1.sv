module main(input clk, input [1:0] x);

  covergroup cg @(posedge clk);
    cp: coverpoint x { bins one = {1}; }
  endgroup

  // the instances that are not supported are not checked
  cg ok = new, stopped = new, opt = new, null_handle;

  always_ff @(posedge clk) stopped.stop();
  initial opt.option.at_least = 2;

  covergroup level @(x);
    coverpoint x;
  endgroup

  level l = new;

  covergroup strobed @(posedge clk);
    type_option.strobe = 1;
    coverpoint x;
  endgroup

  strobed s = new;

endmodule
