module main;

  // The values of arrays are not supported in constant functions. An
  // assignment to an element is hence not an error, but reading it is.
  function automatic int f();
    int a[3];
    a[1] = 3;
    f = a[1];
  endfunction

  localparam P = f();

  p0: assert final (P == 1);

endmodule
