// The defaults of the arguments of a method use the properties and the
// methods of its object (1800-2017 13.5.3).
class A;
  int k = 1;
  static int count = 4;

  function new(int q = count + 3);
    k = q;
  endfunction

  static function int s(int x = count);
    return x;
  endfunction

  virtual function int d();
    return k;
  endfunction

  virtual function int m(int x = d(), int y = this.k, int z = k + count);
    return x * 100 + y * 10 + z;
  endfunction

  task t(int x = k);
    #1 $display("t %0d", x);
  endtask
endclass

class B extends A;
  function new;
    super.new(2);
  endfunction

  function int d();
    return 9;
  endfunction
endclass

module main;
  int hi = 4;
  logic [3:0] x = 1;

  covergroup cg(int n = hi);
    cp : coverpoint x { bins b[] = {[1:n]}; }
  endgroup

  initial begin
    automatic int k = 77;
    automatic int hi = 1;
    static A a = new;
    static B b = new;
    cg c;
    $display("k %0d", a.k);
    $display("s %0d", A::s());
    // the virtual method d is that of B
    $display("m %0d", b.m());
    a.t();
    // one of the 4 bins
    c = new;
    c.sample();
    $display("cg %0.1f", c.get_inst_coverage());
  end
endmodule
