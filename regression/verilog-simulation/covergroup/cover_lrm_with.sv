// Covergroups: the examples of 19.5.1.1 (with) and 19.5.1.2 (set
// expressions).
module top;
  bit [7:0] x;
  bit [3:0] b;

  function automatic bit myfunc(bit [3:0] v);
    return v > 12 || v == 2;
  endfunction

  // 19.5.1.1: mod3[] has a bin for each of the values from 0 to 255 that
  // are evenly divisible by 3: 86 bins.  func[] = b with (...): the name
  // of the coverpoint denotes all its values: func[2], func[13],
  // func[14], func[15].
  covergroup cg with function sample();
    a: coverpoint x
    {
      bins mod3[] = {[0:255]} with (item % 3 == 0);
    }
    coverpoint b
    {
      bins func[] = b with (myfunc(item));
    }
  endgroup

  // 19.5.1.2: a set expression is an array whose elements are assignment
  // compatible with the type of the coverpoint: a parameter, a queue or
  // a dynamic array that is an argument, an array of reals.  A real that
  // is not an integer (2.5) is not a value of the coverpoint (19.5.7).
  localparam int P[3] = '{1, 2, 4};
  localparam real R[3] = '{3.0, 2.5, 5.0};
  covergroup sets (int q[$], bit [3:0] d[]) with function sample();
    cp : coverpoint b { bins p[] = P; bins all_p = (P); }
    cq : coverpoint b { bins q[] = q; }
    cd : coverpoint b { bins d[2] = d; }
    cr : coverpoint b { bins r[] = R; }
  endgroup

  cg g = new;
  sets s;
  int cov, tot;
  real r;
  int qq[$] = '{7, 8, 7};
  bit [3:0] dd[] = '{1, 2, 3, 4, 5};

  initial begin
    s = new(qq, dd);
    r = g.a.get_inst_coverage(cov, tot);  $display("mod3: %0d bins", tot);    // 86
    x = 3; b = 2; g.sample();
    x = 4; b = 3; g.sample();
    x = 255; b = 15; g.sample();
    r = g.a.get_inst_coverage(cov, tot);  $display("mod3: %0d covered", cov); // 3 and 255
    b = 4; s.sample();
    b = 7; s.sample();
    b = 5; s.sample();
  end
endmodule
