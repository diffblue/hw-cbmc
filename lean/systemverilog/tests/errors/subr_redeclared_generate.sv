// 3.13: the name space of a generate block
module top;
  if (1) begin : g
    task t; endtask
    task t; endtask
  end
endmodule
