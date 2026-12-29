// Block event expressions (19.3) of named fork blocks: begin is before
// the processes of the block start, end is when the parent process
// leaves the block: after the join, at once with join_none (the reading
// of simulation/README.md).
module top;
  int d = 0;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  covergroup cg_join @@(begin fj or end fj);
    cd : coverpoint trace("fj", d) { bins b[] = {[0:7]}; }
  endgroup
  covergroup cg_any @@(end fa);
    cd : coverpoint trace("end fa", d) { bins b[] = {[0:7]}; }
  endgroup
  covergroup cg_none @@(end fn);
    cd : coverpoint trace("end fn", d) { bins b[] = {[0:7]}; }
  endgroup
  cg_join cj = new;
  cg_any ca = new;
  cg_none cn = new;

  initial begin
    // time 0: begin fj samples 0; time 2: after both processes, d = 1,
    // end fj samples 1
    fork : fj
      #2 d = 1;
      #1 d = 2;
    join
    // time 3: after the first process, d = 3; end fa samples 3; the
    // other process sets d = 4 at time 4
    fork : fa
      #1 d = 3;
      #2 d = 4;
    join_any
    // time 3: end fn samples 3 at once; d = 5 at time 5
    fork : fn
      #2 d = 5;
    join_none
    #5 $display("%0t d %0d", $time, d);
  end
endmodule
