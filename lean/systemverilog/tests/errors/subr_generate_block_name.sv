// 3.13: a generate block and a function of the same module
module top;
  if (1) begin : f
  end
  function int f; return 0; endfunction
endmodule
