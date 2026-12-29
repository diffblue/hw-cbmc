// Block event expressions (19.3, A.2.11): `begin X` and `end X`, joined
// by `or`, where X is a named block (9.3.4), a task, a function or a
// class method, named in the scope of the covergroup declaration.  The
// typed tree shows what each name denotes (checked in run.sh).
interface bus_if;
  task ping; endtask
endinterface

module child;
  int n;
  task automatic t2; n++; endtask
  always begin : cblk
    #1 n = n + 1;
  end
endmodule

module top;
  int a, i;
  bus_if bus();
  child u1();

  class C;
    int x;
    function void m(int k); x = k; endfunction
    task tk; #1; endtask
    // an embedded covergroup (19.4): the methods of the object
    covergroup ecg @@(begin m or end tk);
      coverpoint x;
    endgroup
    function new; ecg = new; endfunction
  endclass

  class D extends C;
    static function int sf; return 1; endfunction
  endclass

  C h;
  D hd;

  // declared before the blocks and subroutines that they name: the names
  // are resolved at the end of the scope
  covergroup cg @@(begin blk or end blk or begin blk.nested or end t or begin t.inner
                   or end f or begin h.m or end C::m or begin hd.sf or end u1.cblk
                   or begin u1.t2 or end g[1].gb or begin top.ablk or end bus.ping
                   or begin loop_body);
    coverpoint a;
  endgroup
  cg c = new;

  task t; begin : inner a = 1; end endtask
  function int f(int q); return q; endfunction

  for (genvar k = 0; k < 2; k++) begin : g
    initial begin : gb a = k; end
  end

  initial begin : blk
    begin : nested
      a = 2;
    end
  end

  always @(a) begin : ablk
    a <= 0;
  end

  // a named block in an unnamed block without declarations, and in a for
  // loop without a loop variable declaration, is a name of the module
  // (9.3.5, 12.7.1)
  initial begin
    for (i = 0; i < 2; i++) begin : loop_body
      a = i;
    end
  end
endmodule
