// a generate region is not a scope (27.3): its task and the module's
// task have the same name
module top;
  generate
    task t; endtask
  endgenerate
  task t; endtask
endmodule
