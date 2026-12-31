// Elements of associative arrays in constant functions are not supported:
// this is an error, also if the element is only written.

module main;
  function automatic int f();
    int a[int], b[int];
    a[1] = 5;
    return a == b;
  endfunction
  localparam int F = f();
  logic [F:0] w;
  initial $display("%0d", $bits(w));
endmodule
