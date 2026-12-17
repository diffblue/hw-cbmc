module m; function int f(int p, int q = 1); return p + q; endfunction
initial $display(f(, 2)); endmodule
