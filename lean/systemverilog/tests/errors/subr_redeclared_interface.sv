// 3.13: the name space of an interface
interface i;
  task t; endtask
  function void t; endfunction
endinterface
module top; i u(); endmodule
