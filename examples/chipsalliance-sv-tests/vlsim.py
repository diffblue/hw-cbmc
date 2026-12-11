#!/usr/bin/env python3
# -*- coding: utf-8 -*-

import os

from BaseRunner import BaseRunner

# Runaway tests can exhaust the memory of the CI runner, so each vlsim
# process is limited to this much address space, in KiB; set
# VLSIM_MEMORY_LIMIT_KB to override.
MEMORY_LIMIT_KB = int(
    os.environ.get('VLSIM_MEMORY_LIMIT_KB', 4 * 1024 * 1024))

class vlsim(BaseRunner):
    def __init__(self):
        super().__init__(
            'vlsim', 'vlsim', {
                'preprocessing', 'parsing', 'elaboration'
            })

        self.submodule = "third_party/tools/vlsim"
        self.url = f"https://github.com/diffblue/hw-cbmc/tree/{self.get_commit()}"

    def prepare_run_cb(self, tmp_dir, params):
        self.cmd = [self.executable]

        if params['mode'] == 'preprocessing':
            self.cmd.append('--preprocess')
        elif params['mode'] == 'parsing':
            self.cmd += ['--show-parse']

        if params['top_module'] != '':
            self.cmd += ['--top', params['top_module']]

        for incdir in params['incdirs']:
            self.cmd.append('-I' + incdir)

        for define in params['defines']:
            self.cmd.append('-D' + define)

        self.cmd += params['files']

        # Apply the memory limit; 'exec' replaces the shell by vlsim, so
        # that the exit status and the timeout apply to vlsim itself.
        self.cmd = [
            'sh', '-c', 'ulimit -v %d && exec "$@"' % MEMORY_LIMIT_KB, 'sh'
        ] + self.cmd

    def get_version_cmd(self):
        return [self.executable, "--version"]

    def get_version(self):
        version = super().get_version()

        # The full version is the 1st line
        version = version.splitlines()[0].split()

        version.insert(0, self.name)

        return " ".join(version)
