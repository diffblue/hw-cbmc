// The random number generators of processes (1800-2017 18.13, 18.14)
module main;
  int unsigned a, b, c [4], d [4];
  int e [5] = '{1, 2, 3, 4, 5}, f [5] = '{1, 2, 3, 4, 5};
  process p, p1, p2;
  string s, s1, s2;

  initial begin
    p = process::self();
    // the same state gives the same values
    s = p.get_randstate();
    a = $urandom;
    e.shuffle();
    p.set_randstate(s);
    b = $urandom;
    f.shuffle();
    $display("state %0d %0d", a == b, e == f);
    // the same seed gives the same values
    fork
      begin p1 = process::self(); p1.srandom(100); foreach(c[i]) c[i] = $urandom; end
      begin p2 = process::self(); p2.srandom(100); foreach(d[i]) d[i] = $urandom; end
    join
    $display("seed %0d", c == d);
    // different processes have different generators
    fork
      begin p1 = process::self(); s1 = p1.get_randstate(); a = $urandom; end
      begin p2 = process::self(); s2 = p2.get_randstate(); b = $urandom; end
    join
    $display("threads %0d %0d", s1 != s2, a != b);
    // the values of a process do not depend on what others draw (18.14.2)
    p.srandom(1);
    fork begin #1 a = $urandom; end join
    p.srandom(1);
    fork begin void'($urandom); #1 b = $urandom; end join
    $display("drawn %0d", a != b);
    p.srandom(1);
    fork begin #1 a = $urandom; end begin #0 repeat(3) void'($urandom); end join
    p.srandom(1);
    fork begin #1 b = $urandom; end begin #0 repeat(5) void'($urandom); end join
    $display("stable %0d", a == b);
    // $urandom with a seed
    a = $urandom(7); b = $urandom(7);
    $display("urandom %0d", a == b);
  end
endmodule
