// Block event expressions (19.3) of class methods.  `h.m` is the method
// that a call h.m() executes (8.20), on the object that the handle h
// refers to when the method is executed; `C::m` is the method declared
// in class C, on any object; in a covergroup embedded in a class (19.4),
// `m` is the method m of the object of the covergroup (this.m).
module top;
  int who = 0;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  class Base;
    int v;
    covergroup own @@(end put);
      cv : coverpoint trace("end this.put", v) { bins b[] = {5, 6, 9, 107, 108}; }
    endgroup
    function new;
      own = new;
    endfunction
    virtual function void put(int x);
      v = x;
    endfunction
    task run(int n);
      #n;
    endtask
  endclass

  class Derived extends Base;
    virtual function void put(int x);
      v = x + 100;
    endfunction
  endclass

  Base h1, h2, h3;
  Derived d;

  covergroup cg_handle @@(end h1.put);
    cv : coverpoint trace("end h1.put", h1.v) { bins b[] = {5, 108}; }
  endgroup
  covergroup cg_class @@(begin Base::put);
    cw : coverpoint trace("begin Base::put", who) { bins b[] = {1, 2, 5}; }
  endgroup
  covergroup cg_run @@(end Base::run);
    ct : coverpoint trace("end Base::run", int'($time)) { bins b[] = {1, 2}; }
  endgroup

  cg_handle ch = new;
  cg_class cc = new;
  cg_run cr = new;

  initial begin
    h1 = new;       // the objects of h1, h2, h3 are constructed in this order
    h2 = new;
    d = new;
    h3 = d;
    // Base::put on h1's object: end h1.put samples 5, begin Base::put
    // samples who = 1, the embedded covergroup of h1's object samples 5
    who = 1; h1.put(5);
    // Base::put on h2's object: begin Base::put 2, its own covergroup 6
    who = 2; h2.put(6);
    // Derived::put: not Base::put; h3's own covergroup: this.put() is
    // Derived::put (8.20), 107
    who = 3; h3.put(7);
    // h1 refers to the Derived object now: end h1.put 108, the
    // covergroup of that object 108
    h1 = h3;
    who = 4; h1.put(8);
    // Base::put on h2's object: begin Base::put 5, its covergroup 9
    who = 5; h2.put(9);
    // Base::run on two objects at once: ends at times 1 and 2
    fork
      h2.run(2);
      h3.run(1);
    join
    // cg_handle 5, 108: 100%; cg_class 1, 2, 5: 100%; cg_run 1, 2: 100%;
    // own of the first object 5: 1/5 bins, of the second 6, 9: 2/5,
    // of the third 107, 108: 2/5; the type Base::own: (20 + 40 + 40) / 3
    // = 33.33%; overall: (33.33 + 100 + 100 + 100) / 4 = 83.33%.  At each
    // trigger, the instances are sampled in the order of their
    // construction: those of the module first
  end
endmodule
