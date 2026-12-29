// 19.5.1.2: associative arrays are not permitted
module m;
  logic [3:0] a;
  covergroup cg (int m[string]);
    coverpoint a { bins x[] = m; }
  endgroup
endmodule
