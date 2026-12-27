// an expect statement blocks: not allowed in a function (16.17, 13.4.4)
module m(input logic clk, a);
  function automatic void f();
    expect (@(posedge clk) a);
  endfunction
endmodule
