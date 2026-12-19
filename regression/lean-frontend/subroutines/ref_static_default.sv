// a subroutine of a module without a lifetime is static (6.21), and so
// cannot have ref arguments (13.5.2)
module m;
  task t(input int n, ref int x);
    x = n;
  endtask
endmodule
