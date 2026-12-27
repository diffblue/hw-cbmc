// 3.13: a function and a task cannot have the same name in a scope
module top;
  function int t; return 0; endfunction
  initial $display(t());
  task t; endtask
endmodule
