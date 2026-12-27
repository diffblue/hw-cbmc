module m;
  localparam B1 = f(1, 2);
  function integer f(input [31:0] a, output [31:0] o);
    f = 0;
  endfunction
endmodule
