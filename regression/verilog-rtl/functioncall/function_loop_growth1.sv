module main(input int a);

  function automatic int f(int n);
    int v;
    int i;
    v = n;
    for(i = 0; i < 32; i = i + 1) begin
      v = v >>> 5;
      v[19] = 1;
      v[i] = 0;
    end
    f = v;
  endfunction

  wire [31:0] b = f(a);

  // bit 31 is cleared by the last iteration
  p0: assert final (!b[31]);

  // bit 14 is bit 19 of the previous iteration
  p1: assert final (b[14]);

  p2: assert final (b != 5);

  p3: assert final (b == 5);

endmodule
