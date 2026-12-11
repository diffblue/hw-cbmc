module main;
  function void f(int a);
  endfunction
  task t;
  endtask
  always_comb begin f(1); t(); end
  wire x = 1;
  always assert property (x);
endmodule
