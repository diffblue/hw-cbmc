#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import os

from BaseRunner import BaseRunner

# Runaway tests can exhaust the memory of the CI runner, so each svsim
# process is limited to this much address space, in KiB; set
# SVSIM_MEMORY_LIMIT_KB to override.
MEMORY_LIMIT_KB = int(
    os.environ.get('SVSIM_MEMORY_LIMIT_KB', 4 * 1024 * 1024))

class svsim(BaseRunner):
    """The Lean SystemVerilog simulator in lean/systemverilog.

    svsim has no separate preprocessing or parsing modes, so it runs the
    whole front end, and simulates the design, in every mode.
    """
    def __init__(self):
        super().__init__(
            'svsim', 'svsim', {
                'preprocessing', 'parsing', 'elaboration'
            })

        self.submodule = "third_party/tools/svsim"
        self.url = f"https://github.com/diffblue/hw-cbmc/tree/{self.get_commit()}"

    def prepare_run_cb(self, tmp_dir, params):
        self.cmd = [self.executable]

        if params['top_module'] != '':
            self.cmd += ['--top', params['top_module']]

        for incdir in params['incdirs']:
            self.cmd.append('-I' + incdir)

        for define in params['defines']:
            self.cmd.append('-D' + define)

        self.cmd += params['files']

        # Apply the memory limit; 'exec' replaces the shell by svsim, so
        # that the exit status and the timeout apply to svsim itself.
        # macOS rejects 'ulimit -v', in which case svsim runs unlimited.
        self.cmd = [
            'sh', '-c', 'ulimit -v %d 2>/dev/null; exec "$@"' % MEMORY_LIMIT_KB, 'sh'
        ] + self.cmd

    def get_version_cmd(self):
        return ['echo', 'svsim']

    def get_version(self):
        return 'svsim ' + self.get_commit()
